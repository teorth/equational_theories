const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const test = require('node:test');
const vm = require('node:vm');

const page = fs.readFileSync(path.join(__dirname, '../../home_page/graphiti/index.html'), 'utf8');
const script = page.match(/<script>([\s\S]*?)<\/script>/)[1];

function createGraphiti() {
    const elements = new Map();
    const element = id => {
        if (!elements.has(id)) elements.set(id, { style: {}, textContent: '' });
        return elements.get(id);
    };
    const listeners = new Map();
    const window = {
        location: new URL('https://teorth.github.io/equational_theories/graphiti/'),
        addEventListener: (name, callback) => listeners.set(name, callback)
    };
    let loadData;
    const context = vm.createContext({
        console, URLSearchParams, window,
        document: { getElementById: element },
        XMLHttpRequest: class {
            open() {}
            send() {
                loadData = () => {
                    this.status = 200;
                    this.response = JSON.stringify({ timestamp: 0, commit_hash: 'abc' });
                    this.onload();
                };
            }
        }
    });
    vm.runInContext(script, context);
    loadData();

    const rendered = [];
    context.renderGraph = () => {
        rendered.push(window.location.search);
        element('graph').style.display = 'block';
    };

    return {
        element, rendered,
        traverse(query) {
            window.location = new URL(query, window.location.href);
            listeners.get('popstate')();
        }
    };
}

test('navigating to a graph URL renders that graph', () => {
    const app = createGraphiti();
    app.traverse('?render=true&implies=43');

    assert.deepEqual(app.rendered, ['?render=true&implies=43']);
    assert.equal(app.element('container').style.display, 'none');
    assert.equal(app.element('graph').style.display, 'block');
});

test('navigating back to the search URL restores the search form', () => {
    const app = createGraphiti();
    app.traverse('?render=true&implies=43&show_finite_graph=on');
    app.element('finiteGreenBand').style.display = 'block';
    app.traverse('?');

    assert.equal(app.element('container').style.display, 'block');
    assert.equal(app.element('graph').style.display, 'none');
    assert.equal(app.element('finiteGreenBand').style.display, 'none');
});
